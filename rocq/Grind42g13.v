(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74aa. *)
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
               Grind42g12.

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

Lemma CASCADE74aa : forall w,
  hsteps (HB [89197; 19909; 10214; 4223; 2689; 321; 226; 48; 5] 141712 1 10131 (repeat (1, 2) 318675 ++ (2259961, 2) :: (1, 1) :: repeat (1, 2) 4591163 ++ (6457388, 2) :: (1, 1) :: repeat (1, 2) 27761117 ++ (193545173, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [89197; 19909; 10214; 4223; 2689; 321; 226; 48; 5] 460387 1 647481 ((2259961, 2) :: (1, 1) :: repeat (1, 2) 4591163 ++ (6457388, 2) :: (1, 1) :: repeat (1, 2) 27761117 ++ (193545173, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 460387 with (141712 + 318675)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 647481 with (10131 + 2 * 318675)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 951: M pop12 (318675,) *)
  apply (pop12 318675 [89197; 19909; 10214; 4223; 2689; 321; 226; 48; 5] 141712 10131 ((2259961, 2) :: (1, 1) :: repeat (1, 2) 4591163 ++ (6457388, 2) :: (1, 1) :: repeat (1, 2) 27761117 ++ (193545173, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74ab: steps 952-965 of the CASCADE74 chain. *)
