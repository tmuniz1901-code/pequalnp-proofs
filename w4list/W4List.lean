import PEqualNP.Defs.UniformTemplate

namespace W4List
open PEqualNP.UniformTemplate

/-- width-4 order-free rule list: digits 1=x, 2=y (branch pair), 3=v, 4=u -/
def w4List : List Rule := [
  .E 3 4, .eq 3 4, .eq 3 1, .eq 3 2, .prev 29, .prev 32,
  .prev 35, .not 5, .not 6, .not 7, .and 8 6, .and 11 7,
  .and 9 5, .and 13 7, .and 10 5, .and 15 6, .and 2 12, .ex 3 17,
  .and 1 18, .ex 4 19, .and 2 14, .ex 3 21, .and 1 22, .ex 4 23,
  .and 2 16, .ex 3 25, .and 1 26, .ex 4 27, .or 5 20, .or 3 4,
  .or 6 30, .or 31 24, .or 3 4, .or 7 33, .or 34 28, .prev 61,
  .prev 63, .prev 66, .not 36, .not 37, .not 38, .and 39 37,
  .and 42 38, .and 40 36, .and 44 38, .and 41 36, .and 46 37, .and 2 43,
  .ex 3 48, .and 1 49, .ex 4 50, .and 2 45, .ex 3 52, .and 1 53,
  .ex 4 54, .and 2 47, .ex 3 56, .and 1 57, .ex 4 58, .or 36 4,
  .or 60 51, .or 37 3, .or 62 55, .or 3 4, .or 38 64, .or 65 59,
  .prev 92, .prev 95, .prev 97, .not 67, .not 68, .not 69,
  .and 70 68, .and 73 69, .and 71 67, .and 75 69, .and 72 67, .and 77 68,
  .and 2 74, .ex 3 79, .and 1 80, .ex 4 81, .and 2 76, .ex 3 83,
  .and 1 84, .ex 4 85, .and 2 78, .ex 3 87, .and 1 88, .ex 4 89,
  .or 67 4, .or 91 82, .or 3 4, .or 68 93, .or 94 86, .or 69 3,
  .or 96 90, .prev 123, .prev 125, .prev 128, .not 98, .not 99,
  .not 100, .and 101 99, .and 104 100, .and 102 98, .and 106 100, .and 103 98,
  .and 108 99, .and 2 105, .ex 3 110, .and 1 111, .ex 4 112, .and 2 107,
  .ex 3 114, .and 1 115, .ex 4 116, .and 2 109, .ex 3 118, .and 1 119,
  .ex 4 120, .or 98 3, .or 122 113, .or 99 4, .or 124 117, .or 3 4,
  .or 100 126, .or 127 121, .prev 155, .prev 156, .prev 159, .not 129,
  .not 130, .not 131, .and 132 130, .and 135 131, .and 133 129, .and 137 131,
  .and 134 129, .and 139 130, .and 2 136, .ex 3 141, .and 1 142, .ex 4 143,
  .and 2 138, .ex 3 145, .and 1 146, .ex 4 147, .and 2 140, .ex 3 149,
  .and 1 150, .ex 4 151, .or 3 4, .or 129 153, .or 154 144, .or 130 148,
  .or 3 4, .or 131 157, .or 158 152, .prev 186, .prev 188, .prev 190,
  .not 160, .not 161, .not 162, .and 163 161, .and 166 162, .and 164 160,
  .and 168 162, .and 165 160, .and 170 161, .and 2 167, .ex 3 172, .and 1 173,
  .ex 4 174, .and 2 169, .ex 3 176, .and 1 177, .ex 4 178, .and 2 171,
  .ex 3 180, .and 1 181, .ex 4 182, .or 3 4, .or 160 184, .or 185 175,
  .or 161 4, .or 187 179, .or 162 3, .or 189 183, .prev 216, .prev 219,
  .prev 221, .not 191, .not 192, .not 193, .and 194 192, .and 197 193,
  .and 195 191, .and 199 193, .and 196 191, .and 201 192, .and 2 198, .ex 3 203,
  .and 1 204, .ex 4 205, .and 2 200, .ex 3 207, .and 1 208, .ex 4 209,
  .and 2 202, .ex 3 211, .and 1 212, .ex 4 213, .or 191 3, .or 215 206,
  .or 3 4, .or 192 217, .or 218 210, .or 193 4, .or 220 214, .prev 248,
  .prev 250, .prev 252, .not 222, .not 223, .not 224, .and 225 223,
  .and 228 224, .and 226 222, .and 230 224, .and 227 222, .and 232 223, .and 2 229,
  .ex 3 234, .and 1 235, .ex 4 236, .and 2 231, .ex 3 238, .and 1 239,
  .ex 4 240, .and 2 233, .ex 3 242, .and 1 243, .ex 4 244, .or 3 4,
  .or 222 246, .or 247 237, .or 223 3, .or 249 241, .or 224 4, .or 251 245,
  .prev 279, .prev 282, .prev 283, .not 253, .not 254, .not 255,
  .and 256 254, .and 259 255, .and 257 253, .and 261 255, .and 258 253, .and 263 254,
  .and 2 260, .ex 3 265, .and 1 266, .ex 4 267, .and 2 262, .ex 3 269,
  .and 1 270, .ex 4 271, .and 2 264, .ex 3 273, .and 1 274, .ex 4 275,
  .or 3 4, .or 253 277, .or 278 268, .or 3 4, .or 254 280, .or 281 272,
  .or 255 276, .and 29 32, .and 284 35, .ex 3 285, .and 61 63, .and 287 66,
  .ex 3 288, .and 92 95, .and 290 97, .ex 3 291, .and 123 125, .and 293 128,
  .ex 3 294, .and 155 156, .and 296 159, .ex 3 297, .and 186 188, .and 299 190,
  .ex 3 300, .and 216 219, .and 302 221, .ex 3 303, .and 248 250, .and 305 252,
  .ex 3 306, .and 279 282, .and 308 283, .ex 3 309, .and 286 289, .and 311 292,
  .and 312 295, .and 313 298, .and 314 301, .and 315 304, .and 316 307, .and 317 310,
  .ex 2 318, .ex 1 319, .not 320]

set_option maxRecDepth 100000 in
example : w4List.length = 321 := by rfl
set_option maxRecDepth 100000 in
example : WellFormed 4 false w4List = true := by decide +kernel

end W4List
