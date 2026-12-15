import JSP546.TightCore
namespace JSP546.Tight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check15 : check 15 [858, 1, 2, 3, 1, 5, 6, 7, 2, 1, 10, 11, 3, 13, 14] [7, 6, 8, 5, 9, 4, 10, 3, 11, 2, 12, 1, 13, 0, 14] = true := by decide +kernel
#print axioms check15
end JSP546.Tight
