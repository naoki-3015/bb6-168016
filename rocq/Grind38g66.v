(* ================================================================= *)
(* Phase 70: CASCADE70 segments CASCADE70de. *)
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
               Grind38s Grind38g65.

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

Lemma CASCADE70de : forall w,
  hsteps (HB [3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 5999631984 1 4247519628 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1)
         (HB [3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 5999631985 1 4247519630 ((1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1).
Proof.
  intro w.
  rewrite S70rde1.
  rewrite S70rde2.
  (* step 3225: M pop12 (1,) *)
  apply (pop12 1 [3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 5999631984 4247519628 ((1, 1) :: repeat (1, 2) 20232815075 ++ (13738896933, 2) :: (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1); exact S70rde3.
Qed.

(* CASCADE70df: steps 3226-3226 of the CASCADE70 chain. *)
