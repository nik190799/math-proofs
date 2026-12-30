// The nodes of near.cpp and near_high.cpp: pairs (box, type), from the files plane_K.txt that plane.cpp writes (any other file is refused). The type says on which special curves the point lies: none, exactly one, or an exact
// intersection point.
#pragma once
#include "solver.h"
#include "../seven/sha256.h"
static bool nodes(vector<Nd>&V){const D SY=.02;string s;vector<Bx>B;
 const char*H[6]={"5c5c0cf866be1a0390697e9d267e9f209c4b7a7bcf1c934a3dcbe1dd02a14e94","c77afe5194b93f6da91748d528aef470b8775f63cc022cfd5c0cefcfb3e8863a","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","ad3aaa909b9b6df3bcfcfa2a3d2691fede1b67ae1582000f92972a0f3c99e772","b4c70f27aaaa82405b9aea244f72c09473f06bf9ef40adcb396905f45d70e166"};int strips=0;
 for(int f=0;f<6;f++){string nm="plane_"+to_string(f)+".txt";if(sha256(nm)!=H[f]){printf("REFUSED: %s\n",nm.c_str());return false;}ifstream in(nm);D a,b,c,d;while(in>>a>>b>>c>>d){
  if(a<=2.5&&b<2.504){strips++;if(b>2.5+(d<=8?.003:.0005)-1e-5||(d>8&&c<8)){puts("REFUSED: strip");return false;}continue;}B.push_back({a-1e-5,b+1e-5,max(0.,c-1e-5),d+1e-5});}}      // the strips next to x=5/2 are added below
 int raw=B.size();for(int i=0;i<raw;i++){Bx b=B[i];B.push_back({5-b.x1,5-b.x0,b.y0,b.y1});}
 // merge components closer than 0.02
 for(bool ch=true;ch;){ch=false;for(size_t i=0;i<B.size()&&!ch;i++)for(size_t j=0;j<i;j++){D g=.02;if(B[i].x0<B[j].x1+g&&B[j].x0<B[i].x1+g&&B[i].y0<B[j].y1+g&&B[j].y0<B[i].y1+g){B[j]={min(B[i].x0,B[j].x0),max(B[i].x1,B[j].x1),min(B[i].y0,B[j].y0),max(B[i].y1,B[j].y1)};B.erase(B.begin()+i);ch=true;break;}}}
 int cl=0;char buf[99];for(auto b:B){Nd n;n.b=b;snprintf(buf,99,"[%.4f %.4f|%.4f %.4f]",n.b.x0,n.b.x1,n.b.y0,n.b.y1);n.nm=buf;n.cl=cl++;fin(n);V.push_back(n);}
 int nd=V.size();printf("components %d and %d strips, after merging and mirroring %zu\n",raw,strips,B.size());if(raw!=82||strips!=2||B.size()!=135){puts("NOT CLOSED: components");return false;}
 for(D y=0;y<20.01;y+=SY){Nd n;D w=y<8.01?.003:.0005;n.b={2.5-w,2.5+w,y,y+SY};snprintf(buf,99,"S[%.4f]",y);n.nm=buf;n.cl=cl;fin(n);V.push_back(n);}
 {vector<Nd>W;for(int i=0;i<(int)V.size();i++){if(i==nd)nd=-(int)W.size();types(V[i],W);}if(nd<0)nd=-nd;else nd=W.size();V=W;}printf("nodes %zu\n",V.size());if(V.size()!=2638){puts("NOT CLOSED: nodes");return false;}
 return true;}
