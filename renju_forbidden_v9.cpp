// Renju foul checker, C++17, fixed 15x15 board. No external dependencies.
#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <limits>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=15, CELLS=N*N, ROOT=112;
enum Color { EMPTY, BLACK, WHITE };
enum Result : uint8_t { LEGAL, WIN, OVERLINE, DOUBLE4, DOUBLE3, UNKNOWN };
const char* names[]={"legal","five","overline","double-four","double-three"};
struct Tables {
    array<uint8_t,1<<20> val{};
    // Nine possible nonempty extension masks, encoded in four bits.
    static constexpr uint8_t extensions[16]={0,1,2,4,16,17,32,34,64,68};
    Tables(){
        for(int k=0;k<59049;k++){
            int a[11],z=k;
            for(int i=0;i<11;i++){if(i==5){a[i]=1;continue;}a[i]=z%3;z/=3;}
            int run=1;for(int sign:{-1,1})for(int j=1;j<=5&&a[5+sign*j]==1;j++)++run;
            unsigned out=0;
            if(run>=5)out=run==5?1:2;
            else{
                unsigned prev=0;int fours=0;
                for(int s=1;s<=5;s++){
                    if(a[s-1]==1||a[s+5]==1)continue;
                    int b=0,e=0;unsigned mask=0;
                    for(int j=s;j<s+5;j++){b+=a[j]==1;e+=a[j]==0;if(a[j]==1)mask|=1u<<j;}
                    if(b==4&&e==1&&mask!=prev){++fours;prev=mask;}
                }
                unsigned ext=0;
                for(int s=2;s<=5;s++){
                    if(a[s-1]||a[s+4]||a[s-2]==1||a[s+5]==1)continue;
                    int b=0,e=0,q=0;for(int j=s;j<s+4;j++){b+=a[j]==1;if(!a[j]){++e;q=j;}}
                    if(b==3&&e==1)ext|=1u<<(q-2);
                }
                out=(min(fours,2)<<2)|(ext<<4);
            }
            unsigned idx=0;int j=0;
            for(int i=0;i<11;i++)if(i!=5)idx|=unsigned(a[i])<<(2*j++);
            unsigned code=0;
            if(out>>4){for(code=1;code<10&&extensions[code]!=(out>>4);++code){}if(code==10)throw logic_error("bad extension mask");}
            val[idx]=uint8_t((out&15)|(code<<4));
        }
    }
    unsigned lookup(uint64_t z)const{
        return val[(z&1023)|((z>>2)&(1023<<10))];
    }
};
const Tables& tables(){static const Tables t;return t;}
struct Key { array<uint64_t,4> bits{};uint16_t p=0;bool operator==(const Key& o)const{return p==o.p&&bits==o.bits;} };
struct Hash {size_t operator()(const Key& k)const noexcept {uint64_t h=k.p+0x9e3779b97f4a7c15ULL;for(auto x:k.bits){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}return size_t(h);}};
struct Stats {uint64_t nodes=0,lookups=0,expanded=0,hits=0,memoQueries=0,graphBuilds=0,projectQueries=0,projectHits=0;int depth=0,expandedDepth=0;};
// Four bits per direction encode all candidate extension offsets.
struct Probe {uint16_t ext=0;uint8_t n=0,known=4;Result result=UNKNOWN;};
class Renju {
    struct Loc {uint8_t line,shift;};
    array<array<Loc,4>,CELLS> loc{};
    array<uint64_t,6*N-2> lines{};
    array<uint8_t,CELLS> board{};
    array<uint64_t,4> mask{};
    unordered_map<Key,Result,Hash> memo;
    using Words=array<uint64_t,4>;
    uint64_t rng;
    bool projectMode=false, graphReady=false; int activeRoot=0;
    static constexpr int V=CELLS*5;
    using Bits=bitset<CELLS>;
    struct Graph {
        array<array<uint64_t,4>,V> live{}, ancestors{}, futureReads{};
        array<bool,V> valid{};
        int vertices=0,edges=0,maxLive=0;
        double logStates=0,conflictLog=0;
    } graph;
    static array<uint64_t,4> words(const Bits& b){array<uint64_t,4> a{};for(int p=0;p<CELLS;p++)if(b[p])a[p/64]|=1ULL<<(p%64);return a;}
    const Tables& t;
    static constexpr int dirs[4]={1,N,N+1,1-N};
    uint64_t next(){rng^=rng>>12;rng^=rng<<25;rng^=rng>>27;return rng*2685821657736338717ULL;}
    unsigned randomBelow(unsigned n){uint64_t x,threshold=(uint64_t(0)-n)%n;do{x=next();}while(x<threshold);return unsigned(x%n);}
    void put(int p,int v){unsigned delta=board[p]^v;if(!delta)return;for(auto l:loc[p])lines[l.line]^=uint64_t(delta)<<l.shift;board[p]=v;}
    void toggleBlack(int p){for(auto l:loc[p])lines[l.line]^=1ULL<<l.shift;board[p]^=BLACK;}
    // Aggregate the four byte-coded directions directly. The inherited
    // straight four contributes one four and no other local pattern.
    unsigned direction(int p,int d) const {
        auto l=loc[p][d];return t.lookup(lines[l.line]>>(l.shift-10));
    }
    Probe probe(int p,int depth,int known=-1){
        ++stats.nodes;stats.depth=max(stats.depth,depth);
        unsigned c0=known==0?4:direction(p,0);
        unsigned c1=known==1?4:direction(p,1);
        unsigned c2=known==2?4:direction(p,2);
        unsigned c3=known==3?4:direction(p,3);
        stats.lookups+=known<0?4:3;
        Probe a;a.known=known<0?4:known;
        unsigned flags=c0|c1|c2|c3;
        if(flags&1){a.result=WIN;return a;}
        if(flags&2){a.result=OVERLINE;return a;}
        if(((c0&12)+(c1&12)+(c2&12)+(c3&12))>=8){a.result=DOUBLE4;return a;}
        unsigned ng=(c0>=16)+(c1>=16)+(c2>=16)+(c3>=16);
        if(ng<2){a.result=LEGAL;return a;}
        a.ext=uint16_t((c0>>4)|(c1&240)|((c2&240)<<4)|((c3&240)<<8));a.n=ng;
        return a;
    }
    Result solve(int p,const Probe& a,int depth){
        // Root is fixed. For depth 0,1,2 the set and last move uniquely
        // determine the entire path; no transposition can occur.
        mask[p/64]|=1ULL<<(p%64);
        if(depth<3){
            ++stats.expanded;stats.expandedDepth=max(stats.expandedDepth,depth);
            toggleBlack(p);Result r=resolve(p,a,depth);toggleBlack(p);
            mask[p/64]^=1ULL<<(p%64);return r;
        }
        Key key{};
        if(depth>=3){
            key={mask,uint16_t(p)};
            if(!graphReady && (projectMode || stats.expanded>=64)){
                // At entry p is still empty, all other mask bits are ancestors.
                // Temporarily restore the initial board for the static graph.
                for(int q=0;q<CELLS;q++)if(q!=p&&(mask[q/64]>>(q%64)&1))put(q,EMPTY);
                prepareGraph(activeRoot%N,activeRoot/N,false);
                for(int q=0;q<CELLS;q++)if(q!=p&&(mask[q/64]>>(q%64)&1))put(q,BLACK);
                ++stats.graphBuilds;
            }
            if(graphReady){
                int v=p*5+a.known;
                assert(graph.valid[v]);
                for(int i=0;i<4;i++){
                    assert((mask[i]&~graph.ancestors[v][i])==0);
                    key.bits[i]&=graph.live[v][i];
                }
                key.p=uint16_t(CELLS+v); // disjoint from exact keys
                ++stats.projectQueries;
            }
            ++stats.memoQueries;
            auto it=memo.find(key);
            if(it!=memo.end()){
                ++stats.hits;if(graphReady)++stats.projectHits;
                mask[p/64]^=1ULL<<(p%64);return it->second;
            }
        }
        ++stats.expanded;stats.expandedDepth=max(stats.expandedDepth,depth);toggleBlack(p);Result r=resolve(p,a,depth);toggleBlack(p);
        if(depth>=3)memo.emplace(key,r);
        mask[p/64]^=1ULL<<(p%64);
        return r;
    }
    struct Child {uint16_t q;uint16_t ext;uint8_t n,known;};
    struct Pending {uint8_t n;array<Child,2> c;};
    Result resolve(int p,const Probe& a,int depth){
        int yes=0,np=0,remaining=a.n;array<Pending,4> pending;
        unsigned active=a.ext;
        while(active){
            int i=0;
#if defined(__GNUC__) || defined(__clang__)
            i=__builtin_ctz(active)/4;
#else
            while(!(active&(15u<<(4*i))))++i;
#endif
            unsigned z=Tables::extensions[(active>>(4*i))&15];active&=~(15u<<(4*i));--remaining;
            Pending& u=pending[np];u.n=0;bool good=false;
            while(z){
                int j;
#if defined(__GNUC__) || defined(__clang__)
                j=__builtin_ctz(z);
#else
                j=0;for(unsigned qbits=z;!(qbits&1);qbits>>=1)++j;
#endif
                z&=z-1;
                int q=p+(j-3)*dirs[i];auto b=probe(q,depth+1,i);
                if(b.result==LEGAL){good=true;++yes;break;}
                if(b.result==UNKNOWN)u.c[u.n++]={uint16_t(q),b.ext,b.n,b.known};
            }
            if(!good&&u.n)++np;
            if(yes>=2)return DOUBLE3;
            if(yes+np+remaining<2)return LEGAL;
        }
        // Shuffle indices, not the larger child descriptors.
        int order[4]={0,1,2,3};for(int i=np-1;i>0;--i)swap(order[i],order[randomBelow(i+1)]);
        for(int i=0;i<np;i++){
            auto& u=pending[order[i]];unsigned start=u.n==2?randomBelow(2):0;
            auto test=[&](const Child& c){return solve(c.q,Probe{c.ext,c.n,c.known,UNKNOWN},depth+1)==LEGAL;};
            if(test(u.c[start]) || (u.n==2 && test(u.c[start^1])))++yes;
            if(yes>=2)return DOUBLE3;
            if(yes+np-i-1<2)return LEGAL;
        }
        return LEGAL;
    }
public:
    Stats stats;
    explicit Renju(uint64_t seed=1,bool project=false):rng(seed?seed:1),projectMode(project),t(tables()){
        uint64_t wall=0;for(int i=0;i<N+10;i++)wall|=2ULL<<(2*i);lines.fill(wall);
        for(int y=0;y<N;y++)for(int x=0;x<N;x++){
            int p=y*N+x;loc[p]={Loc{uint8_t(y),uint8_t(2*(x+5))},Loc{uint8_t(N+x),uint8_t(2*(y+5))},Loc{uint8_t(3*N-1+x-y),uint8_t(2*(x+5))},Loc{uint8_t(4*N-1+x+y),uint8_t(2*(x+5))}};
            for(auto l:loc[p])lines[l.line]&=~(3ULL<<l.shift);
        }
        memo.reserve(64);
    }
    void place(int x,int y,int v){if(x<0||x>=N||y<0||y>=N||v<0||v>2)throw invalid_argument("bad placement");put(y*N+x,v);}
    void load(const string& s){if(s.size()!=CELLS)throw invalid_argument("board must have 225 cells");for(int p=0;p<CELLS;p++){int c=s[p]=='.'?0:s[p]=='X'?1:s[p]=='O'?2:-1;if(c<0)throw invalid_argument("use .XO");put(p,c);}}
    string snapshot()const{string s;for(auto v:board)s+=".XO"[v];return s;}
    // Conservative forward closure of all possible recursive placements.
    // Only used for diagnostics / a certified instance-specific state bound.
    struct Bounds {int reachable,internal;};
    Bounds bounds(int x,int y,Bits* hset=nullptr) const {
        if(x<0||x>=N||y<0||y>=N||board[y*N+x])throw invalid_argument("target must be empty");
        array<uint8_t,CELLS> reach{},allowed{};allowed.fill(1);
        array<int,CELLS> queue{};int root=y*N+x,tail=0;
        constexpr int dx[4]={1,0,1,1},dy[4]={0,1,1,-1};
        auto at=[&](int xx,int yy)->int {return xx<0||xx>=N||yy<0||yy>=N?WHITE:board[yy*N+xx];};
        // A five-window already filled except for root and q (or q alone)
        // makes q terminal in every descendant; it can never be expanded.
        // Keep the *initial* unrestricted reach count for terminal probes.
        Bits terminal;
        for(int p=0;p<CELLS;p++)for(int d=0;d<4;d++){
            int xx=p%N,yy=p/N,ex=xx+4*dx[d],ey=yy+4*dy[d];
            if(ex<0||ex>=N||ey<0||ey>=N)continue;
            int missing=-1,n=0;bool bad=false;
            for(int j=0;j<5;j++){
                int q=(yy+j*dy[d])*N+xx+j*dx[d];
                if(board[q]==WHITE){bad=true;break;}
                if(board[q]==EMPTY&&q!=root){missing=q;++n;}
            }
            if(!bad&&n==1)terminal.set(missing);
        }
        auto closure=[&](){
            reach.fill(0);int head=0;tail=1;queue[0]=root;reach[root]=1;
            while(head<tail){
                int p=queue[head++],px=p%N,py=p/N;
                for(int d=0;d<4;d++)for(int off=0;off<4;off++){
                    int sx=px-off*dx[d],sy=py-off*dy[d];
                    auto cell=[&](int j){return at(sx+j*dx[d],sy+j*dy[d]);};
                    if(cell(-1)!=EMPTY||cell(4)!=EMPTY||cell(-2)==BLACK||cell(5)==BLACK)continue;
                    int missing=-1,n=0;bool bad=false;
                    for(int j=0;j<4;j++){
                        int c=cell(j);if(c==WHITE){bad=true;break;}
                        int q=(sy+j*dy[d])*N+sx+j*dx[d];
                        if(c==EMPTY&&!reach[q]){missing=q;++n;}
                    }
                    if(!bad&&n==1&&allowed[missing]){reach[missing]=1;queue[tail++]=missing;}
                }
            }
        };
        closure();const int initial=tail;
        for(int p=0;p<CELLS;p++)if(terminal[p])allowed[p]=0;
        closure();
        // Iteratively discard points that cannot be expanded. An actual
        // expanded non-root point has incoming straight four and two other
        // candidate-three directions. Terminal probes need NOT belong to
        // allowed: tolerate one missing interior point for their extension.
        while(true){
            array<uint8_t,CELLS> next{};next[root]=1;int internal=1;
            for(int i=1;i<tail;i++){
                int p=queue[i],px=p%N,py=p/N,nd=0;
                for(int d=0;d<4;d++){
                    bool possible=false;
                    for(int off=0;off<4&&!possible;off++){
                        int sx=px-off*dx[d],sy=py-off*dy[d];
                        auto cell=[&](int j){return at(sx+j*dx[d],sy+j*dy[d]);};
                        if(cell(-1)!=EMPTY||cell(4)!=EMPTY||cell(-2)==BLACK||cell(5)==BLACK)continue;
                        int nr=0,missing=0;bool bad=false;
                        for(int j=0;j<4;j++){
                            int c=cell(j);if(c==WHITE){bad=true;break;}
                            int q=(sy+j*dy[d])*N+sx+j*dx[d];
                            if(c==EMPTY){++nr;missing+=!reach[q];}
                        }
                        possible=!bad&&nr>=2&&missing<=1;
                    }
                    nd+=possible;
                }
                if(nd>=3){next[p]=1;++internal;}
            }
            if(internal==tail){if(hset){hset->reset();for(int i=0;i<tail;i++)hset->set(queue[i]);}return {initial,internal};}
            allowed=next;closure();
        }
    }
    // On the *initial* board, build a conservative directed graph of
    // expanded (point, incoming direction) states. A terminal child need
    // not belong to H, but its local reads MUST be included.
    struct GraphBounds {int internal,vertices,edges,maxLive;double logStates,conflictLog;};
    GraphBounds prepareGraph(int x,int y,bool countConflicts=true){
        Bits h;auto b=bounds(x,y,&h);int root=y*N+x,rv=root*5+4;
        constexpr int dx[4]={1,0,1,1},dy[4]={0,1,1,-1};
        auto at=[&](int xx,int yy)->int{return xx<0||xx>=N||yy<0||yy>=N?WHITE:board[yy*N+xx];};
        auto footprint=[&](int p){Bits f;for(int d=0;d<4;d++)for(int j=-5;j<=5;j++){
            int xx=p%N+j*dx[d],yy=p/N+j*dy[d];if(xx>=0&&xx<N&&yy>=0&&yy<N)f.set(yy*N+xx);
        }return f;};
        vector<vector<int>> adj(V);vector<Bits> read(V),past(V);
        array<array<vector<int>,4>,CELLS> cand;
        // A possible transition p -> q forms four including both p and q.
        // Other initially empty interior points must be expanded ancestors.
        for(int p=0;p<CELLS;p++)if(h[p])for(int d=0;d<4;d++)for(int off=0;off<4;off++){
            int sx=p%N-off*dx[d],sy=p/N-off*dy[d];
            auto cell=[&](int j){return at(sx+j*dx[d],sy+j*dy[d]);};
            if(cell(-1)!=EMPTY||cell(4)!=EMPTY||cell(-2)==BLACK||cell(5)==BLACK)continue;
            int pos[4];bool bad=false;
            for(int j=0;j<4;j++){if(cell(j)==WHITE){bad=true;break;}pos[j]=(sy+j*dy[d])*N+sx+j*dx[d];}
            if(bad)continue;
            for(int j=0;j<4;j++){
                int q=pos[j];if(q==p||q==root||board[q]!=EMPTY)continue;
                bool ok=true;for(int k=0;k<4;k++)if(k!=j&&board[pos[k]]==EMPTY&&!h[pos[k]])ok=false;
                if(ok)cand[p][d].push_back(q);
            }
        }
        for(int p=0;p<CELLS;p++)if(h[p])for(int d=0;d<4;d++){
            auto& c=cand[p][d];sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
        }
        vector<int> reach{rv};array<bool,V> seen{};seen[rv]=true;int edges=0;
        for(size_t i=0;i<reach.size();i++){
            int v=reach[i],p=v/5,in=v%5;read[v]=footprint(p);
            for(int d=0;d<4;d++)if(d!=in)for(int q:cand[p][d]){
                read[v]|=footprint(q);
                if(h[q]){int u=q*5+d;adj[v].push_back(u);++edges;if(!seen[u]){seen[u]=true;reach.push_back(u);}}
            }
        }
        // For every reachable vertex, union all future read masks and
        // mark that vertex's point as a possible ancestor of descendants.
        vector<Bits> future(V);array<int,V> mark{};int stamp=0;
        for(int v:reach){
            ++stamp;vector<int> q{v};mark[v]=stamp;
            for(size_t i=0;i<q.size();i++){
                int u=q[i];future[v]|=read[u];past[u].set(v/5);
                for(int w:adj[u])if(mark[w]!=stamp){mark[w]=stamp;q.push_back(w);}
            }
        }
        // Empty subsets of all white-free five windows. Filling one is
        // impossible on a nonterminal history. For a particular vertex,
        // remove the two fixed black points (root and vertex itself).
        vector<Bits> windows;
        if(countConflicts)for(int p=0;p<CELLS;p++)for(int d=0;d<4;d++){
            int xx=p%N,yy=p/N,ex=xx+4*dx[d],ey=yy+4*dy[d];
            if(ex<0||ex>=N||ey<0||ey>=N)continue;
            Bits e;bool bad=false;
            for(int j=0;j<5;j++){
                int q=(yy+j*dy[d])*N+xx+j*dx[d];
                if(board[q]==WHITE){bad=true;break;}
                if(board[q]==EMPTY&&q!=root)e.set(q);
            }
            if(!bad&&e.any())windows.push_back(e);
        }
        graph=Graph{};graph.vertices=int(reach.size());graph.edges=edges;long double states=0,conflicts=0;
        for(int v:reach){
            Bits live=past[v]&future[v];live.reset(root);live.reset(v/5);
            graph.live[v]=words(live);graph.ancestors[v]=words(past[v]);graph.futureReads[v]=words(future[v]);graph.valid[v]=true;
            int k=int(live.count());graph.maxLive=max(graph.maxLive,k);states+=ldexp(1.L,k);
            if(!countConflicts){conflicts+=ldexp(1.L,k);continue;}
            array<vector<Bits>,6> edgesBySize;bool impossible=false;
            for(auto e:windows){e.reset(v/5);if(e.none()){impossible=true;break;}if((e&~live).none())edgesBySize[e.count()].push_back(e);}
            if(impossible&&v!=rv)continue; // only nonterminal states counted
            Bits used;long double bound=ldexp(1.L,k);
            for(int n=1;n<=5;n++)for(auto& e:edgesBySize[n])if((e&used).none()){
                used|=e;bound*=1-ldexp(1.L,-n);
            }
            conflicts+=bound;
        }
        graph.logStates=double(log2(states));graph.conflictLog=double(log2(max(1.L,conflicts)));graphReady=true;
        return {b.internal,graph.vertices,graph.edges,graph.maxLive,graph.logStates,graph.conflictLog};
    }
    int reachable(int x,int y) const {return bounds(x,y).reachable;}
    Result check(int x,int y){if(x<0||x>=N||y<0||y>=N||board[y*N+x])throw invalid_argument("target must be empty");stats={};int p=y*N+x;auto a=probe(p,0);if(a.result!=UNKNOWN)return a.result;graphReady=false;activeRoot=p;if(!memo.empty())memo.clear();mask.fill(0);return solve(p,a,0);}

};
#ifndef RENJU_LIBRARY
using Clock=chrono::steady_clock;
struct Fixture{const char* name;vector<pair<int,int>> b,w;Result r;};
void fixtures(Renju& g){
    vector<Fixture> fs={{"empty",{},{},LEGAL},{"double-three",{{-1,0},{1,0},{0,-1},{0,1}},{},DOUBLE3},{"blocked three",{{-1,0},{1,0},{0,-1},{0,1}},{{-2,0}},LEGAL},{"double-four",{{-1,0},{1,0},{2,0},{0,-1},{0,1},{0,2}},{},DOUBLE4},{"overline",{{-3,0},{-2,0},{-1,0},{1,0},{2,0}},{},OVERLINE},{"five overrides overline",{{-2,0},{-1,0},{1,0},{2,0},{0,-3},{0,-2},{0,-1},{0,1},{0,2}},{},WIN},{"same-line double-four",{{-3,0},{-2,0},{1,0},{3,0},{4,0}},{},DOUBLE4},{"recursive false three",{{-1,0},{1,0},{0,-1},{0,1},{2,-1},{2,1},{1,-1},{3,1}},{{-3,0}},LEGAL},{"false three by overline",{{-1,0},{1,0},{0,-1},{0,1},{2,-3},{2,-2},{2,-1},{2,1},{2,2}},{{-3,0}},LEGAL}};
    for(auto& f:fs){g.load(string(CELLS,'.'));for(auto p:f.b)g.place(p.first+7,p.second+7,BLACK);for(auto p:f.w)g.place(p.first+7,p.second+7,WHITE);auto b=g.snapshot();if(g.check(7,7)!=f.r||g.snapshot()!=b)throw runtime_error(f.name);}
    cout<<"fixtures passed: "<<fs.size()<<'\n';
}
string generate(mt19937_64& r,int mode,int p){
    string b(CELLS,'.');auto rnd=[&](int n){return int(r()%n);};
    if(mode==0||mode==2){vector<int> v;for(int q=0;q<CELLS;q++)if(q!=p)v.push_back(q);shuffle(v.begin(),v.end(),r);int k=4+rnd(27);for(int i=0;i<2*k;i++)b[v[i]]=i<k?'X':'O';}
    else{int d[4]={1,15,16,-14};shuffle(d,d+4,r);for(int i=0;i<2;i++)b[p-d[i]]=b[p+d[i]]='X';bool reserved[CELLS]={};reserved[p]=true;for(int i:d)reserved[p-2*i]=reserved[p+2*i]=true;for(int yy=2;yy<13;yy++)for(int xx=2;xx<13;xx++){int q=yy*N+xx;if(!reserved[q]&&b[q]=='.'){int k=rnd(100);b[q]=k<17?'X':k<24?'O':'.';}}}
    return b;
}
// Certified transfer-matrix bound for binary 5-by-L strips: no horizontal
// or vertical run of five selected points. State = five trailing run lengths.
void stripBound(){
    constexpr int S=3125; constexpr int pw[5]={1,5,25,125,625};
    vector<array<int,31>> tr(S);
    for(int i=0;i<S;i++)for(int m=0;m<31;m++){
        int j=0;bool ok=true;
        for(int r=0;r<5;r++)if(m>>r&1){int a=i/pw[r]%5;if(a==4){ok=false;break;}j+=(a+1)*pw[r];}
        tr[i][m]=ok?j:-1;
    }
    array<uint64_t,S> v{},w{};v.fill(1);
    for(int t=0;t<10;t++){
        w.fill(0);for(int i=0;i<S;i++)for(int j:tr[i])if(j>=0)w[i]+=v[j];v=w;
    }
    w.fill(0);for(int i=0;i<S;i++)for(int j:tr[i])if(j>=0)w[i]+=v[j];
    // Max w[i] <= 31^11; 4*w[i] and 115*v[i] fit uint64_t.
    long double ratio=0;
    for(int i=0;i<S;i++){
        if(4*w[i]>115*v[i])throw runtime_error("strip certificate failed");
        ratio=max(ratio,(long double)w[i]/v[i]);
    }
    array<long double,S> a{},b{};a.fill(1);
    for(int t=0;t<N;t++){b.fill(0);for(int i=0;i<S;i++)for(int j:tr[i])if(j>=0)b[i]+=a[j];a=b;}
    cout<<setprecision(15)<<"verified inequalities: "<<S<<"; max ratio="<<ratio<<"; certified lambda=115/4\n";
    cout<<"area base="<<pow(115.L/4,1.L/5)<<"; finite 5x"<<N<<" strip count="<<scientific<<a[0]<<"; log2 subset bound for "<<N<<"x"<<N<<"="<<fixed<<((N/5)*log2(a[0])+N*(N%5))<<'\n';
}
// Two projected tests of the same necessary directional property.
// The direction has a run of exactly four containing another virtual stone.
// Radius 3 is a relaxation at the outer boundary, which is safe for counting.
void pathBound(){
    int verified=0;uint64_t assignments=0;array<int,2> typeCount{};
    for(int pattern=0;pattern<729;pattern++){
        int a[6],z=pattern,free=0;for(int& x:a){x=z%3;z/=3;free+=x==2;}
        int id[6],n=0;for(int j=0;j<6;j++)id[j]=a[j]==2?n++:-1;
        int keep[2][6]{},nk[2]{};
        for(int k=0;k<2;k++)for(int side=0;side<2;side++)for(int i=0,taken=0;i<3;i++){
            int j=side?3+i:2-i;if(a[j]==2&&taken<k+1){keep[k][nk[k]++]=id[j];++taken;}
        }
        uint64_t support[2]{};
        for(int m=0;m<(1<<free);m++){
            int b[6];for(int j=0;j<6;j++)b[j]=a[j]==2?((m>>id[j])&1):a[j];
            int l=0,r=0;while(l<3&&b[2-l])++l;while(r<3&&b[3+r])++r;
            bool added=false;for(int j=3-l;j<3+r;j++)added|=a[j]==2;
            if(l+r==3&&added)for(int k=0;k<2;k++){
                unsigned key=0;for(int j=0;j<nk[k];j++)key|=((m>>keep[k][j])&1)<<j;support[k]|=1ULL<<key;
            }
            ++assignments;
        }
        int good[2]{};for(int k=0;k<2;k++)for(auto t=support[k];t;t&=t-1)++good[k];
        // Each pair of probabilities is coordinatewise <= (1/2,1/2)
        // or (3/4,3/8). Verify using exact integer inequalities.
        bool A=2*good[0]<=(1<<nk[0])&&2*good[1]<=(1<<nk[1]);
        bool B=4*good[0]<=3*(1<<nk[0])&&8*good[1]<=3*(1<<nk[1]);
        if(!A&&!B)throw runtime_error("joint projection lemma failed");
        ++typeCount[A?0:1];++verified;
    }
    // q = P(center unselected OR at least 2 of the four tests pass).
    // Direction probability numerators have denominator 8.
    auto qnum=[](int n,int mode){int p[4];for(int i=0;i<4;i++)p[i]=i<n?(mode?3:6):4;
        int z=1;for(int x:p)z*=8-x;
        for(int i=0;i<4;i++){int t=p[i];for(int j=0;j<4;j++)if(j!=i)t*=8-p[j];z+=t;}
        return 8192-z;
    };
    // Exact outward-rounded fixed point: each multiplication fits uint64_t.
    constexpr uint64_t scale=1ULL<<30;
    auto mul=[](uint64_t a,uint64_t b){return (a*b+scale-1)/scale;};
    uint64_t maximum=0;
    cout<<setprecision(16)<<"direction patterns="<<verified<<", assignments="<<assignments<<", type A="<<typeCount[0]<<", type B only="<<typeCount[1]<<'\n';
    for(int n=0;n<=4;n++){
        uint64_t a=qnum(n,0)*(scale/8192),b=qnum(n,1)*(scale/8192),v=scale;
        for(int i=0;i<3;i++)v=mul(v,a);for(int i=0;i<4;i++)v=mul(v,b);
        if(1000*v>321*scale)throw runtime_error("mixed projection certificate failed");
        maximum=max(maximum,v);
        cout<<"type B directions="<<n<<", q1="<<qnum(n,0)<<"/8192, q2="<<qnum(n,1)<<"/8192, product upper="<<double(v)/scale<<'\n';
    }
    // Raise read-9 inequality to 27/95 and read-17 to 68/95.
    // The resulting event probability is <= (321/1000)^((m-2)/95).
    long double base=2*pow(321.L/1000,1.L/95);
    cout<<"verified integer product upper <= 321/1000; read counts=9,17\n";
    cout<<"certified empty-cell base="<<base<<"; rounded-up base="<<ceil(base*1e9L)/1e9L<<'\n';
}
int main(int argc,char**argv){try{
    int cases=20000,stress=100000;uint64_t seed=202612120405ULL;string dump;bool input=false,project=false,graphStats=false;
    for(int i=1;i<argc;i++){string a=argv[i];if(a=="--path-bound"){pathBound();return 0;}else if(a=="--strip-bound"){stripBound();return 0;}else if(a=="--stdin")input=true;else if(a=="--project")project=true;else if(a=="--graph-stats")graphStats=true;else if(i+1<argc){string v=argv[++i];if(a=="--cases")cases=stoi(v);else if(a=="--stress")stress=stoi(v);else if(a=="--seed")seed=stoull(v);else if(a=="--dump")dump=v;else throw invalid_argument(a);}else throw invalid_argument(a);}
    auto start=Clock::now();Renju g(seed,project);if(input){string b;int x,y;while(cin>>b>>x>>y){g.load(b);cout<<int(g.check(x,y));if(graphStats){auto gb=g.prepareGraph(x,y);cout<<' '<<gb.internal<<' '<<gb.vertices<<' '<<gb.edges<<' '<<gb.maxLive<<' '<<gb.logStates<<' '<<gb.conflictLog;}cout<<'\n';}return 0;}
    if(cases<1||stress<0)throw invalid_argument("bad counts");
    cout<<fixed<<setprecision(3)<<"table setup ms: "<<chrono::duration<double,milli>(Clock::now()-start).count()<<"; table bytes: "<<sizeof(Tables)<<'\n';fixtures(g);
    mt19937_64 r(seed);ofstream file;if(!dump.empty()){file.open(dump);if(!file)throw runtime_error("cannot open dump");}
    auto emit=[&](const string& b,int p,Result res){if(file.is_open())file<<b<<' '<<p%N<<' '<<p/N<<' '<<int(res)<<'\n';};
    pair<int,uint64_t> bestScore{-1,0};string best;Stats bs;Result br=LEGAL;
    for(int mode=0;mode<3;mode++){
        unordered_set<string> seen;vector<double> ns;uint64_t nodes=0,lookups=0,hits=0,maxnodes=0,memoQueries=0,graphBuilds=0,projectQueries=0,projectHits=0,reachSum=0,emptySum=0,internalSum=0;double conflictSum=0,liveSum=0,logSum=0,oldLogSum=0,graphVSum=0;int maxLive=0;int maxReach=0;int maxdepth=0;array<int,5> out{};
        while(int(ns.size())<cases){int p=ROOT;if(mode==2){int j=r()%56;p=j<15?j:j<30?210+j-15:j<43?(j-29)*15:(j-42)*15+14;}string b=generate(r,mode,p);string key=b+char(p);if(!seen.insert(key).second)continue;g.load(b);auto t0=Clock::now();auto res=g.check(p%N,p/N);auto t1=Clock::now();ns.push_back(chrono::duration<double,nano>(t1-t0).count());if(g.snapshot()!=b)throw runtime_error("board not restored");emit(b,p,res);++out[res];auto s=g.stats;nodes+=s.nodes;lookups+=s.lookups;hits+=s.hits;memoQueries+=s.memoQueries;graphBuilds+=s.graphBuilds;projectQueries+=s.projectQueries;projectHits+=s.projectHits;auto bound=g.bounds(p%N,p/N);int k=bound.reachable;internalSum+=bound.internal;if(graphStats){auto gb=g.prepareGraph(p%N,p/N);liveSum+=gb.maxLive;logSum+=gb.logStates;conflictSum+=gb.conflictLog;graphVSum+=gb.vertices;maxLive=max(maxLive,gb.maxLive);int h=bound.internal;oldLogSum+=h==1?0:log2(1.+ldexp(double(h-1),h-2));}if(bound.internal<=s.expandedDepth)throw runtime_error("internal bound violated");if(k<=s.depth)throw runtime_error("closure bound violated");reachSum+=k;emptySum+=count(b.begin(),b.end(),'.');maxReach=max(maxReach,k);maxnodes=max(maxnodes,s.nodes);maxdepth=max(maxdepth,s.depth);if(p==ROOT&&make_pair(s.depth,s.nodes)>bestScore){bestScore={s.depth,s.nodes};best=b;bs=s;br=res;}}
        sort(ns.begin(),ns.end());double total=0;for(double x:ns)total+=x;cout<<(mode==0?"random":mode==1?"targeted":"edge")<<": "<<cases<<" unique; mean="<<total/cases<<" ns, median="<<ns[cases/2]<<" ns, p95="<<ns[(95LL*cases-1)/100]<<" ns; mean nodes="<<double(nodes)/cases<<", mean lookups="<<double(lookups)/cases<<", max nodes="<<maxnodes<<", depth="<<maxdepth<<", hits="<<hits<<", memo queries="<<memoQueries<<", graph builds="<<graphBuilds<<", projected queries="<<projectQueries<<", projection hits="<<projectHits<<", mean reachable="<<double(reachSum)/cases<<", mean internal="<<double(internalSum)/cases<<", mean empty="<<double(emptySum)/cases<<", max reachable="<<maxReach<<"; results=";for(int x:out)cout<<x<<' ';cout<<'\n';if(graphStats)cout<<"  graph: mean vertices="<<graphVSum/cases<<", mean max-live="<<liveSum/cases<<", max-live="<<maxLive<<", mean log2 state bound="<<logSum/cases<<", conflict mean log2 bound="<<conflictSum/cases<<", old mean log2 bound="<<oldLogSum/cases<<'\n';
    }
    string b=best;g.load(b);g.check(7,7);pair<int,uint64_t> cur={g.stats.depth,g.stats.nodes};unordered_set<string> seen;uint64_t hits=0,graphBuilds=0,projectQueries=0,projectHits=0;int accepted=0;
    for(int i=0;i<stress;i++){
        if(i&&i%1500==0){b=(i/1500%3)?best:generate(r,1,ROOT);g.load(b);g.check(7,7);cur={g.stats.depth,g.stats.nodes};}
        int x=2+r()%11,y=2+r()%11,p=y*N+x;if(p==ROOT)continue;char old=b[p],v;do{v=".XO"[r()%3];}while(v==old);b[p]=v;if(!seen.insert(b).second){b[p]=old;continue;}g.place(x,y,v=='.'?0:v=='X'?1:2);auto res=g.check(7,7);auto s=g.stats;hits+=s.hits;graphBuilds+=s.graphBuilds;projectQueries+=s.projectQueries;projectHits+=s.projectHits;auto bound=g.bounds(7,7);if(bound.reachable<=s.depth||bound.internal<=s.expandedDepth)throw runtime_error("stress closure bound violated");emit(b,ROOT,res);auto score=make_pair(s.depth,s.nodes);if(score>bestScore){bestScore=score;best=b;bs=s;br=res;}if(score>=cur||r()%500==0){cur=score;++accepted;}else{b[p]=old;g.place(x,y,old=='.'?0:old=='X'?1:2);}
    }
    cout<<"stress: "<<seen.size()<<" unique boards; accepted="<<accepted<<", hits="<<hits<<", graph builds="<<graphBuilds<<", projected queries="<<projectQueries<<", projection hits="<<projectHits<<"; observed record depth="<<bs.depth<<", nodes="<<bs.nodes<<", lookups="<<bs.lookups<<", result="<<names[br]<<'\n';for(int y=0;y<N;y++){for(int x=0;x<N;x++)cout<<(y*N+x==ROOT?'*':best[y*N+x]);cout<<'\n';}
    g.load(best);auto bound=g.bounds(7,7);cout<<"record reachable="<<bound.reachable<<", internal="<<bound.internal<<", empty="<<count(best.begin(),best.end(),'.')<<'\n';if(graphStats){auto gb=g.prepareGraph(7,7);cout<<"record graph: vertices="<<gb.vertices<<", edges="<<gb.edges<<", max-live="<<gb.maxLive<<", log2 state bound="<<gb.logStates<<", conflict log2 state bound="<<gb.conflictLog<<'\n';}array<double,1000> time{};uint64_t nn=0;for(auto& a:time){auto t0=Clock::now();auto rr=g.check(7,7);a=chrono::duration<double,nano>(Clock::now()-t0).count();if(rr!=br)throw runtime_error("random order changed result");nn+=g.stats.nodes;}sort(time.begin(),time.end());cout<<"record replay 1000 orderings: median="<<time[500]<<" ns; mean nodes="<<double(nn)/1000<<'\n';
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}}
#endif
