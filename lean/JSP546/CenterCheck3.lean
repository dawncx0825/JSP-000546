import JSP546.CenterCore
namespace JSP546.Center
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check12 : check 12 = true := by decide +kernel
#print axioms check12
theorem check13 : check 13 = true := by decide +kernel
#print axioms check13
theorem check14 : check 14 = true := by decide +kernel
#print axioms check14
theorem check15 : check 15 = true := by decide +kernel
#print axioms check15
end JSP546.Center
