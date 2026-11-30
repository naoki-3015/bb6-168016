(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72fs. *)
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
               Grind40g104.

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

Lemma CASCADE72fs : forall w,
  hsteps (HB [27605; 5645; 2904; 285; 44; 20] 44936 1 5975 (repeat (1, 2) 147296 ++ (450930, 2) :: (1, 1) :: repeat (1, 2) 1700203 ++ (400318, 2) :: (1, 1) :: repeat (1, 2) 7467886 ++ (1598607, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [27605; 5645; 2904; 285; 44; 20] 192232 1 300567 ((450930, 2) :: (1, 1) :: repeat (1, 2) 1700203 ++ (400318, 2) :: (1, 1) :: repeat (1, 2) 7467886 ++ (1598607, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 192232 with (44936 + 147296)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 300567 with (5975 + 2 * 147296)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 5126: M pop12 (147296,) *)
  apply (pop12 147296 [27605; 5645; 2904; 285; 44; 20] 44936 5975 ((450930, 2) :: (1, 1) :: repeat (1, 2) 1700203 ++ (400318, 2) :: (1, 1) :: repeat (1, 2) 7467886 ++ (1598607, 2) :: (1, 1) :: repeat (1, 2) 38418319 ++ (476269115, 2) :: (1, 1) :: repeat (1, 2) 1100922964 ++ (242752935, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72ft: steps 5127-5133 of the CASCADE72 chain. *)
