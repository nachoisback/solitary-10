import Solitary10.Certificate
set_option maxRecDepth 8192

namespace Solitary10

def certOmega6_e2 : CertTree := (.forceFactor 5 2 31 .small (.branchPrime 8 [(7, .small, (.branchPrime 14 [(11, .small, (.branchPrime 20 [(13, .small, (.lbCursorBump 69 (.v5SplitForce 11 [(3221, (.pratt 10 [(2, 2, .small), (5, 1, .small), (7, 1, .small), (23, 1, .small)]))] (.ubPrune [] []) (.v5SplitForce 31 [(17351, (.pratt 11 [(2, 1, .small), (5, 2, .small), (347, 1, .small)]))] (.ubPrune [] []) (.branchPrime5 97 [] [(.esc 211 .small), (.comp 3), (.comp 7)] (.ubPrune [97] [])))))), (17, .small, (.lbCursorBump 31 (.ubPrune [37] [(33, 3), (35, 5)]))), (19, .small, (.lbCursorBump 25 (.ubPrune [29] [(25, 5), (27, 3)])))] [(15, 3)] (.ubPrune [23, 29] [(21, 3), (25, 5), (27, 3)]))), (13, .small, (.branchPrime 18 [(17, .small, (.lbCursorBump 21 (.ubPrune [23] [(21, 3)])))] [(15, 3)] (.ubPrune [19, 23] [(21, 3)])))] [(9, 3)] (.ubPrune [17, 19, 23] [(15, 3), (21, 3)])))] [] (.ubPrune [11, 13, 17, 19] [(9, 3), (15, 3)])))
theorem check_omega6_e2 : checkCert (rootState 6 2) certOmega6_e2 = true := by decide

def certOmega6_e4 : CertTree := (.forceFactor 5 4 11 .small (.forceFactor 5 4 71 .small (.branchPrime 8 [(7, .small, (.branchPrime 18 [(13, .small, (.lbCursorBump 39 (.v5SplitOverflow 71 [(211, .small), (2221, (.pratt 2 [(2, 2, .small), (3, 1, .small), (5, 1, .small), (37, 1, .small)]))] (.v5SplitForce 11 [(3221, (.pratt 10 [(2, 2, .small), (5, 1, .small), (7, 1, .small), (23, 1, .small)]))] (.ubPrune [] []) (.branchPrime5 48 [] [(.esc 579281 (.pratt 11 [(2, 4, .small), (5, 1, .small), (13, 1, .small), (557, 1, .small)]))] (.ubPrune [49] [])))))), (17, .small, (.lbCursorBump 23 (.v5SplitOverflow 71 [(211, .small), (2221, (.pratt 2 [(2, 2, .small), (3, 1, .small), (5, 1, .small), (37, 1, .small)]))] (.v5SplitForce 11 [(3221, (.pratt 10 [(2, 2, .small), (5, 1, .small), (7, 1, .small), (23, 1, .small)]))] (.ubPrune [] []) (.branchPrime5 26 [] [] (.ubPrune [27] []))))))] [(9, 3), (15, 3)] (.ubPrune [19, 23] [(21, 3)])))] [] (.ubPrune [13, 17, 19] [(9, 3), (15, 3)]))))
theorem check_omega6_e4 : checkCert (rootState 6 4) certOmega6_e4 = true := by decide

def certOmega6_e6 : CertTree := (.forceFactor 5 6 19531 (.pratt 13 [(2, 1, .small), (3, 2, .small), (5, 1, .small), (7, 1, .small), (31, 1, .small)]) (.branchPrime 8 [(7, .small, (.branchPrime 12 [(11, .small, (.branchPrime 14 [(13, .small, (.lbCursorBump 25 (.ubPrune [29] [(25, 5), (27, 3)])))] [] (.ubPrune [17, 19] [(15, 3)])))] [(9, 3)] (.ubPrune [13, 17, 19] [(15, 3)])))] [] (.ubPrune [11, 13, 17, 19] [(9, 3), (15, 3)])))
theorem check_omega6_e6 : checkCert (rootState 6 6) certOmega6_e6 = true := by decide

def certOmega6_e8 : CertTree := (.forceFactor 5 8 19 .small (.forceFactor 5 8 31 .small (.forceFactor 5 8 829 .small (.ubPrune [7, 11] [(9, 3)]))))
theorem check_omega6_e8 : checkCert (rootState 6 8) certOmega6_e8 = true := by decide

def certOmega6_e10 : CertTree := (.forceFactor 5 10 12207031 (.pratt 6 [(2, 1, .small), (3, 1, .small), (5, 1, .small), (11, 1, .small), (71, 1, .small), (521, 1, .small)]) (.branchPrime 8 [(7, .small, (.branchPrime 12 [(11, .small, (.branchPrime 14 [(13, .small, (.lbCursorBump 25 (.ubPrune [29] [(25, 5), (27, 3)])))] [] (.ubPrune [17, 19] [(15, 3)])))] [(9, 3)] (.ubPrune [13, 17, 19] [(15, 3)])))] [] (.ubPrune [11, 13, 17, 19] [(9, 3), (15, 3)])))
theorem check_omega6_e10 : checkCert (rootState 6 10) certOmega6_e10 = true := by decide

def certOmega6_e12 : CertTree := (.forceFactor 5 12 305175781 (.pratt 6 [(2, 2, .small), (3, 2, .small), (5, 1, .small), (7, 1, .small), (13, 1, .small), (31, 1, .small), (601, 1, .small)]) (.branchPrime 8 [(7, .small, (.branchPrime 12 [(11, .small, (.branchPrime 14 [(13, .small, (.lbCursorBump 25 (.ubPrune [29] [(25, 5), (27, 3)])))] [] (.ubPrune [17, 19] [(15, 3)])))] [(9, 3)] (.ubPrune [13, 17, 19] [(15, 3)])))] [] (.ubPrune [11, 13, 17, 19] [(9, 3), (15, 3)])))
theorem check_omega6_e12 : checkCert (rootState 6 12) certOmega6_e12 = true := by decide

def certOmega6_e14 : CertTree := (.forceFactor 5 14 11 .small (.forceFactor 5 14 31 .small (.forceFactor 5 14 71 .small (.forceFactor 5 14 181 .small (.forceFactor 5 14 1741 (.pratt 2 [(2, 2, .small), (3, 1, .small), (5, 1, .small), (29, 1, .small)]) (.ubPrune [] []))))))
theorem check_omega6_e14 : checkCert (rootState 6 14) certOmega6_e14 = true := by decide

def certOmega6_e16 : CertTree := (.forceFactor 5 16 409 .small (.forceFactor 5 16 466344409 (.pratt 7 [(2, 3, .small), (3, 1, .small), (17, 1, .small), (31, 1, .small), (36871, 1, (.pratt 15 [(2, 1, .small), (3, 1, .small), (5, 1, .small), (1229, 1, (.pratt 2 [(2, 2, .small), (307, 1, .small)]))]))]) (.ubPrune [7, 11, 13] [(9, 3)])))
theorem check_omega6_e16 : checkCert (rootState 6 16) certOmega6_e16 = true := by decide

def certOmega6_e18 : CertTree := (.forceFactor 5 18 191 .small (.forceFactor 5 18 6271 (.pratt 11 [(2, 1, .small), (3, 1, .small), (5, 1, .small), (11, 1, .small), (19, 1, .small)]) (.forceFactor 5 18 3981071 (.pratt 17 [(2, 1, .small), (5, 1, .small), (19, 1, .small), (23, 1, .small), (911, 1, .small)]) (.ubPrune [7, 11] [(9, 3)]))))
theorem check_omega6_e18 : checkCert (rootState 6 18) certOmega6_e18 = true := by decide

def certOmega6_e20 : CertTree := (.forceFactor 5 20 31 .small (.forceFactor 5 20 379 .small (.forceFactor 5 20 19531 (.pratt 13 [(2, 1, .small), (3, 2, .small), (5, 1, .small), (7, 1, .small), (31, 1, .small)]) (.forceFactor 5 20 519499 (.pratt 2 [(2, 1, .small), (3, 2, .small), (7, 2, .small), (19, 1, .small), (31, 1, .small)]) (.ubPrune [7] [])))))
theorem check_omega6_e20 : checkCert (rootState 6 20) certOmega6_e20 = true := by decide

end Solitary10
