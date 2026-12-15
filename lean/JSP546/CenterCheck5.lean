import JSP546.CenterCore
namespace JSP546.Center
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check20 : check 20 = true := by decide +kernel
#print axioms check20
theorem check21 : check 21 = true := by decide +kernel
#print axioms check21
theorem check22 : check 22 = true := by decide +kernel
#print axioms check22
theorem check23 : check 23 = true := by decide +kernel
#print axioms check23
end JSP546.Center
