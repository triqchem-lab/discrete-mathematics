
int ROW[9] = { 0, 0, 0, 1, 1, 1, 2, 2, 2 };
int COL[9] = { 0, 1, 2, 0, 1, 2, 0, 1, 2 };
int ACC[729];
int u9[9];
int v9[9];
int w9[9];

int main(){
  int i = 0;
  while (i < 729) { ACC[i] = 0; i = i + 1; }
  int k = 0;
  while (k < 23) {
    int p = PK[k];
    int a = 0;
    while (a < 9) {
      int t = p - (p/3)*3;
      if (t == 2) { t = 0 - 1; }
      u9[a] = t;
      p = p / 3;
      a = a + 1;
    }
    p = PK[23 + k];
    a = 0;
    while (a < 9) {
      int t = p - (p/3)*3;
      if (t == 2) { t = 0 - 1; }
      v9[a] = t;
      p = p / 3;
      a = a + 1;
    }
    p = PK[46 + k];
    a = 0;
    while (a < 9) {
      int t = p - (p/3)*3;
      if (t == 2) { t = 0 - 1; }
      w9[a] = t;
      p = p / 3;
      a = a + 1;
    }
    int ax = 0;
    while (ax < 9) {
      int ay = 0;
      while (ay < 9) {
        int az = 0;
        while (az < 9) {
          ACC[ax*81 + ay*9 + az] = ACC[ax*81 + ay*9 + az] + u9[ax]*v9[ay]*w9[az];
          az = az + 1;
        }
        ay = ay + 1;
      }
      ax = ax + 1;
    }
    k = k + 1;
  }
  int mism = 0;
  int hits = 0;
  int fires = 0;
  int cx = 0;
  while (cx < 9) {
    int cy = 0;
    while (cy < 9) {
      int cz = 0;
      while (cz < 9) {
        int s = ACC[cx*81 + cy*9 + cz];
        while (s < 0) { s = s + 3; }
        while (s > 2) { s = s - 3; }
        int e = 0;
        if (ROW[cx] == ROW[cz]) {
          if (COL[cx] == ROW[cy]) {
            if (COL[cy] == COL[cz]) { e = 1; }
          }
        }
        fires = fires + e;
        if (s != e) { mism = mism + 1; }
        if (e == 1) {
          if (s == 1) { hits = hits + 1; }
        }
        cz = cz + 1;
      }
      cy = cy + 1;
    }
    cx = cx + 1;
  }
  return mism*4 + (27 - hits)*2 + (fires - 27);
}
