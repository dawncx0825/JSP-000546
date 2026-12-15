import JSP546.TightCore
namespace JSP546.Tight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check13 : check 13 [231, 1, 2, 3, 1, 5, 6, 7, 2, 1, 10, 11, 3] [6, 5, 7, 4, 8, 3, 9, 2, 10, 1, 11, 0, 12] = true := by decide +kernel
#print axioms check13
end JSP546.Tight
