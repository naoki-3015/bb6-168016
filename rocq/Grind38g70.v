(* ================================================================= *)
(* Phase 70: CASCADE70 segments CASCADE70di. *)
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
               Grind38s Grind38g69.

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

Lemma CASCADE70di : forall w,
  hsteps (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 44713149780 1 13738896932 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 105259407756 ++ w) 1)
         (HB [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 44713149781 1 13738896934 ((1, 1) :: repeat (1, 2) 105259407756 ++ w) 1).
Proof.
  intro w.
  rewrite S70rdi1.
  rewrite S70rdi2.
  (* step 3234: M pop12 (1,) *)
  apply (pop12 1 [26232447061; 3052983444; 1181183951; 735811771; 83962875; 42618613; 20005395; 11093051; 2675963; 1361450; 131450; 43587; 24413; 5311; 2881; 1065; 556; 50; 14; 5] 44713149780 13738896932 ((1, 1) :: repeat (1, 2) 105259407756 ++ w) 1); exact S70rdi3.
Qed.

(* CASCADE70dj: steps 3235-3235 of the CASCADE70 chain. *)
