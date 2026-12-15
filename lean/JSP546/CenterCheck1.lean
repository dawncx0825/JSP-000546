import JSP546.CenterCore
namespace JSP546.Center
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check4 : check 4 = true := by decide +kernel
#print axioms check4
theorem check5 : check 5 = true := by decide +kernel
#print axioms check5
theorem check6 : check 6 = true := by decide +kernel
#print axioms check6
theorem check7 : check 7 = true := by decide +kernel
#print axioms check7
end JSP546.Center
