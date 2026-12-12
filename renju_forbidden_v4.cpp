// Renju foul checker, C++17, fixed 15x15 board. No external dependencies.
#include <algorithm>
#include <array>
#include <cassert>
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
enum Result { LEGAL, WIN, OVERLINE, DOUBLE4, DOUBLE3, UNKNOWN };
const char* names[]={"legal","five","overline","double-four","double-three"};
struct Tables {
    array<uint16_t,1024> tern{};
    array<uint16_t,59049> val{};
    Tables(){
        for(int c=0;c<1024;c++){int t=0;for(int j=4;j>=0;j--)t=t*3+((c>>(2*j))&3);tern[c]=t;}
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
            val[k]=out;
        }
    }
    unsigned lookup(uint64_t z)const{
        unsigned lo=z&1023,hi=(z>>12)&1023;
        return val[tern[lo]+243*tern[hi]];
    }
};
const Tables& tables(){static const Tables t;return t;}
struct Key { array<uint64_t,4> bits{};uint16_t p=0;bool operator==(const Key& o)const{return p==o.p&&bits==o.bits;} };
struct Hash {size_t operator()(const Key& k)const noexcept {uint64_t h=k.p+0x9e3779b97f4a7c15ULL;for(auto x:k.bits){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}return size_t(h);}};
struct Stats {uint64_t nodes=0,lookups=0,expanded=0,hits=0,memoQueries=0;int depth=0,expandedDepth=0;};
struct Group {uint8_t dir=0,n=0;array<uint16_t,2> q{};};
struct Probe {Result result=UNKNOWN;uint8_t n=0;array<Group,4> g{};};
class Renju {
    struct Loc {uint8_t line,shift;};
    array<array<Loc,4>,CELLS> loc{};
    array<uint64_t,6*N-2> lines{};
    array<uint8_t,CELLS> board{};
    array<uint64_t,4> mask{};
    unordered_map<Key,Result,Hash> memo;
    uint64_t rng;
    const Tables& t;
    static constexpr int dirs[4]={1,N,N+1,1-N};
    uint64_t next(){rng^=rng>>12;rng^=rng<<25;rng^=rng>>27;return rng*2685821657736338717ULL;}
    unsigned randomBelow(unsigned n){uint64_t x,threshold=(uint64_t(0)-n)%n;do{x=next();}while(x<threshold);return unsigned(x%n);}
    void put(int p,int v){unsigned delta=board[p]^v;if(!delta)return;for(auto l:loc[p])lines[l.line]^=uint64_t(delta)<<l.shift;board[p]=v;}
    Probe probe(int p,int depth,int known=-1){
        ++stats.nodes;stats.depth=max(stats.depth,depth);
        unsigned flags=0,fours=known>=0;Probe a;
        for(int i=0;i<4;i++){
            if(i==known)continue;
            auto l=loc[p][i];unsigned c=t.lookup(lines[l.line]>>(l.shift-10));++stats.lookups;
            flags|=c&3;fours+=(c>>2)&3;
            if(c>>4){auto& g=a.g[a.n++];g.dir=i;for(int j=0;j<7;j++)if((c>>4)&(1u<<j)){assert(g.n<2);g.q[g.n++]=uint16_t(p+(j-3)*dirs[i]);}}
        }
        if(flags&1)a.result=WIN;else if(flags&2)a.result=OVERLINE;else if(fours>=2)a.result=DOUBLE4;else if(a.n<2)a.result=LEGAL;
        return a;
    }
    Result solve(int p,const Probe& a,int depth){
        // Root is fixed. For depth 0,1,2 the set and last move uniquely
        // determine the entire path; no transposition can occur.
        mask[p/64]|=1ULL<<(p%64);
        Key key{};
        if(depth>=3){
            key={mask,uint16_t(p)}; ++stats.memoQueries;
            auto it=memo.find(key);
            if(it!=memo.end()){++stats.hits;mask[p/64]^=1ULL<<(p%64);return it->second;}
        }
        ++stats.expanded;stats.expandedDepth=max(stats.expandedDepth,depth);put(p,BLACK);Result r=resolve(a,depth);put(p,EMPTY);
        mask[p/64]^=1ULL<<(p%64);
        if(depth>=3)memo.emplace(key,r);
        return r;
    }
    struct Child {uint16_t q;Probe a;};
    struct Pending {uint8_t n=0;array<Child,2> c{};};
    Result resolve(const Probe& a,int depth){
        int yes=0,np=0;array<Pending,4> pending{};
        for(int i=0;i<a.n;i++){
            auto& g=a.g[i];Pending u;bool good=false;
            for(int j=0;j<g.n;j++){
                int q=g.q[j];auto b=probe(q,depth+1,g.dir);
                if(b.result==LEGAL){good=true;++yes;break;}
                if(b.result==UNKNOWN)u.c[u.n++]={uint16_t(q),b};
            }
            if(!good&&u.n)pending[np++]=u;
            if(yes>=2)return DOUBLE3;
            if(yes+np+a.n-i-1<2)return LEGAL;
        }
        // Shuffle indices, not the larger child descriptors.
        int order[4]={0,1,2,3};for(int i=np-1;i>0;--i)swap(order[i],order[randomBelow(i+1)]);
        for(int i=0;i<np;i++){
            auto& u=pending[order[i]];unsigned start=u.n==2?randomBelow(2):0;
            for(int j=0;j<u.n;j++){auto& c=u.c[(start+j)%u.n];if(solve(c.q,c.a,depth+1)==LEGAL){++yes;break;}}
            if(yes>=2)return DOUBLE3;
            if(yes+np-i-1<2)return LEGAL;
        }
        return LEGAL;
    }
public:
    Stats stats;
    explicit Renju(uint64_t seed=1):rng(seed?seed:1),t(tables()){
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
    Bounds bounds(int x,int y) const {
        if(x<0||x>=N||y<0||y>=N||board[y*N+x])throw invalid_argument("target must be empty");
        array<uint8_t,CELLS> reach{},allowed{};allowed.fill(1);
        array<int,CELLS> queue{};int root=y*N+x,tail=0;
        constexpr int dx[4]={1,0,1,1},dy[4]={0,1,1,-1};
        auto at=[&](int xx,int yy)->int {return xx<0||xx>=N||yy<0||yy>=N?WHITE:board[yy*N+xx];};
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
            if(internal==tail)return {initial,internal};
            allowed=next;closure();
        }
    }
    int reachable(int x,int y) const {return bounds(x,y).reachable;}
    Result check(int x,int y){if(x<0||x>=N||y<0||y>=N||board[y*N+x])throw invalid_argument("target must be empty");stats={};int p=y*N+x;auto a=probe(p,0);if(a.result!=UNKNOWN)return a.result;if(!memo.empty())memo.clear();mask.fill(0);return solve(p,a,0);}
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
int main(int argc,char**argv){try{
    int cases=20000,stress=100000;uint64_t seed=20261215;string dump;bool input=false;
    for(int i=1;i<argc;i++){string a=argv[i];if(a=="--stdin")input=true;else if(i+1<argc){string v=argv[++i];if(a=="--cases")cases=stoi(v);else if(a=="--stress")stress=stoi(v);else if(a=="--seed")seed=stoull(v);else if(a=="--dump")dump=v;else throw invalid_argument(a);}else throw invalid_argument(a);}
    auto start=Clock::now();Renju g(seed);if(input){string b;int x,y;while(cin>>b>>x>>y){g.load(b);cout<<int(g.check(x,y))<<'\n';}return 0;}
    if(cases<1||stress<0)throw invalid_argument("bad counts");
    cout<<fixed<<setprecision(3)<<"table setup ms: "<<chrono::duration<double,milli>(Clock::now()-start).count()<<"; table bytes: "<<sizeof(Tables)<<'\n';fixtures(g);
    mt19937_64 r(seed);ofstream file;if(!dump.empty()){file.open(dump);if(!file)throw runtime_error("cannot open dump");}
    auto emit=[&](const string& b,int p,Result res){if(file.is_open())file<<b<<' '<<p%N<<' '<<p/N<<' '<<int(res)<<'\n';};
    pair<int,uint64_t> bestScore{-1,0};string best;Stats bs;Result br=LEGAL;
    for(int mode=0;mode<3;mode++){
        unordered_set<string> seen;vector<double> ns;uint64_t nodes=0,lookups=0,hits=0,maxnodes=0,memoQueries=0,reachSum=0,emptySum=0,internalSum=0;int maxReach=0;int maxdepth=0;array<int,5> out{};
        while(int(ns.size())<cases){int p=ROOT;if(mode==2){int j=r()%56;p=j<15?j:j<30?210+j-15:j<43?(j-29)*15:(j-42)*15+14;}string b=generate(r,mode,p);string key=b+char(p);if(!seen.insert(key).second)continue;g.load(b);auto t0=Clock::now();auto res=g.check(p%N,p/N);auto t1=Clock::now();ns.push_back(chrono::duration<double,nano>(t1-t0).count());if(g.snapshot()!=b)throw runtime_error("board not restored");emit(b,p,res);++out[res];auto s=g.stats;nodes+=s.nodes;lookups+=s.lookups;hits+=s.hits;memoQueries+=s.memoQueries;auto bound=g.bounds(p%N,p/N);int k=bound.reachable;internalSum+=bound.internal;if(bound.internal<=s.expandedDepth)throw runtime_error("internal bound violated");if(k<=s.depth)throw runtime_error("closure bound violated");reachSum+=k;emptySum+=count(b.begin(),b.end(),'.');maxReach=max(maxReach,k);maxnodes=max(maxnodes,s.nodes);maxdepth=max(maxdepth,s.depth);if(p==ROOT&&make_pair(s.depth,s.nodes)>bestScore){bestScore={s.depth,s.nodes};best=b;bs=s;br=res;}}
        sort(ns.begin(),ns.end());double total=0;for(double x:ns)total+=x;cout<<(mode==0?"random":mode==1?"targeted":"edge")<<": "<<cases<<" unique; mean="<<total/cases<<" ns, median="<<ns[cases/2]<<" ns, p95="<<ns[(95LL*cases-1)/100]<<" ns; mean nodes="<<double(nodes)/cases<<", mean lookups="<<double(lookups)/cases<<", max nodes="<<maxnodes<<", depth="<<maxdepth<<", hits="<<hits<<", memo queries="<<memoQueries<<", mean reachable="<<double(reachSum)/cases<<", mean internal="<<double(internalSum)/cases<<", mean empty="<<double(emptySum)/cases<<", max reachable="<<maxReach<<"; results=";for(int x:out)cout<<x<<' ';cout<<'\n';
    }
    string b=best;g.load(b);g.check(7,7);pair<int,uint64_t> cur={g.stats.depth,g.stats.nodes};unordered_set<string> seen;uint64_t hits=0;int accepted=0;
    for(int i=0;i<stress;i++){
        if(i&&i%1500==0){b=(i/1500%3)?best:generate(r,1,ROOT);g.load(b);g.check(7,7);cur={g.stats.depth,g.stats.nodes};}
        int x=2+r()%11,y=2+r()%11,p=y*N+x;if(p==ROOT)continue;char old=b[p],v;do{v=".XO"[r()%3];}while(v==old);b[p]=v;if(!seen.insert(b).second){b[p]=old;continue;}g.place(x,y,v=='.'?0:v=='X'?1:2);auto res=g.check(7,7);auto s=g.stats;hits+=s.hits;auto bound=g.bounds(7,7);if(bound.reachable<=s.depth||bound.internal<=s.expandedDepth)throw runtime_error("stress closure bound violated");emit(b,ROOT,res);auto score=make_pair(s.depth,s.nodes);if(score>bestScore){bestScore=score;best=b;bs=s;br=res;}if(score>=cur||r()%500==0){cur=score;++accepted;}else{b[p]=old;g.place(x,y,old=='.'?0:old=='X'?1:2);}
    }
    cout<<"stress: "<<seen.size()<<" unique boards; accepted="<<accepted<<", hits="<<hits<<"; observed record depth="<<bs.depth<<", nodes="<<bs.nodes<<", lookups="<<bs.lookups<<", result="<<names[br]<<'\n';for(int y=0;y<N;y++){for(int x=0;x<N;x++)cout<<(y*N+x==ROOT?'*':best[y*N+x]);cout<<'\n';}
    g.load(best);auto bound=g.bounds(7,7);cout<<"record reachable="<<bound.reachable<<", internal="<<bound.internal<<", empty="<<count(best.begin(),best.end(),'.')<<'\n';array<double,1000> time{};uint64_t nn=0;for(auto& a:time){auto t0=Clock::now();auto rr=g.check(7,7);a=chrono::duration<double,nano>(Clock::now()-t0).count();if(rr!=br)throw runtime_error("random order changed result");nn+=g.stats.nodes;}sort(time.begin(),time.end());cout<<"record replay 1000 orderings: median="<<time[500]<<" ns; mean nodes="<<double(nn)/1000<<'\n';
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}}
#endif
