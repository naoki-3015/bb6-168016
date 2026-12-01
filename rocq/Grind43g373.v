(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75wm. *)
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
               Grind43g372.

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

Lemma CASCADE75wm : forall w,
  hsteps (HB [188517; 107716; 13662; 2550; 749; 546; 91; 49; 14; 5] 233497 1 3 (repeat (1, 2) 918157 ++ (2759654, 2) :: (1, 1) :: repeat (1, 2) 7719162 ++ (9986561, 2) :: (1, 1) :: repeat (1, 2) 65738720 ++ (63110958, 2) :: (1, 1) :: repeat (1, 2) 422180662 ++ (3012558230, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [188517; 107716; 13662; 2550; 749; 546; 91; 49; 14; 5] 1151654 1 1836317 ((2759654, 2) :: (1, 1) :: repeat (1, 2) 7719162 ++ (9986561, 2) :: (1, 1) :: repeat (1, 2) 65738720 ++ (63110958, 2) :: (1, 1) :: repeat (1, 2) 422180662 ++ (3012558230, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 1151654 with (233497 + 918157)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1836317 with (3 + 2 * 918157)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 17328: M pop12 (918157,) *)
  apply (pop12 918157 [188517; 107716; 13662; 2550; 749; 546; 91; 49; 14; 5] 233497 3 ((2759654, 2) :: (1, 1) :: repeat (1, 2) 7719162 ++ (9986561, 2) :: (1, 1) :: repeat (1, 2) 65738720 ++ (63110958, 2) :: (1, 1) :: repeat (1, 2) 422180662 ++ (3012558230, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75wn: steps 17329-17335 of the CASCADE75 chain. *)
