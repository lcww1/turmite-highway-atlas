import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLRLRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨205,2772,11,10⟩,0x37ffff7feffdff8ff3fe7fc6f01e,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 49636042979
def period : Nat := 280

def a0 : Packed := ⟨(212,2773),.west,0x303000000000000000006080300000000000000000c0600000000000000000000000403010103030000000007080604040703000000000c080707070401000000000009080007040100000000000000000805000000⟩
def a64 : Packed := ⟨(208,2773),.east,0x303000000000000000006080300000000000000000c06000303010103030000000005060604040703000000090a0606060706030000000e0b080707040403000000000b090007040200000000000000000805000000⟩
def a128 : Packed := ⟨(212,2779),.east,0x303010100000000000000030704010000000000000006090400000000000000000c06010403010103030000000006070604040703000000090b0707070706030000000e0b090808070704000000000b090008090904000000000000000907040300⟩
def a192 : Packed := ⟨(206,2777),.east,0x3030303000000000000000307070300000000000000060a0500030301010202000c070205060604040502000000090a0606060703000000090e0b08070706030000000e0c0b0908070704000000000b090008090904000000000000000907040300⟩
def a256 : Packed := ⟨(210,2781),.west,0x303000001000000000000030806050400000000000000060c0a0400000000000000080d0601040301010303000d080206070604040703000000090b0707070704010000090e0b09080807040100000e0c0b0908070805000000000b090008090904000000000000000907040300⟩
def a280 : Packed := ⟨(210,2775),.west,0x303000003030000000000030806060803000000000000060c0c0600000000000000080d0702040301010303000d080207080604040703000000090c0807070704010000090e0c09080807040100000e0c0b0908070805000000000b090008090904000000000000000907040300⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLRLRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRLRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRLRLLRL.blank_if_entry
