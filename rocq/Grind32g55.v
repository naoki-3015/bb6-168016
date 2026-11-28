(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64cu. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind32e44 Grind32e57 Grind32g54.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE64cu : forall w,
  hsteps (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424151 1 56957932 ((1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424152 1 56957933 (repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  (* step 3080: P POP *)
  rewrite NUM64X384.
  rewrite NUM64X385.
  apply (sPOP1 [335853941; 68161605; 37351354; 9823275; 5805225; 994087; 525874; 62734; 13141; 6734; 532; 64; 5] 523424151 56957932 (repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64cv: steps 3081-3081 of the CASCADE64 chain. *)
