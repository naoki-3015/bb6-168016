(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aua. *)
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
               Grind46g785.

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

Lemma CASCADE78aua : forall w,
  hsteps (HB [156653; 1715; 1259; 223; 113; 0] 307478 1 552949 (repeat (1, 2) 1320529 ++ (24674534, 2) :: (1, 1) :: repeat (1, 2) 51762732 ++ (66004314, 2) :: (1, 1) :: repeat (1, 2) 362533757 ++ (642947097, 2) :: (1, 1) :: repeat (1, 2) 2368696912 ++ (4680741133, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [156653; 1715; 1259; 223; 113; 0] 1628007 1 3194007 ((24674534, 2) :: (1, 1) :: repeat (1, 2) 51762732 ++ (66004314, 2) :: (1, 1) :: repeat (1, 2) 362533757 ++ (642947097, 2) :: (1, 1) :: repeat (1, 2) 2368696912 ++ (4680741133, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 1628007 with (307478 + 1320529)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 3194007 with (552949 + 2 * 1320529)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 32491: M pop12 (1320529,) *)
  apply (pop12 1320529 [156653; 1715; 1259; 223; 113; 0] 307478 552949 ((24674534, 2) :: (1, 1) :: repeat (1, 2) 51762732 ++ (66004314, 2) :: (1, 1) :: repeat (1, 2) 362533757 ++ (642947097, 2) :: (1, 1) :: repeat (1, 2) 2368696912 ++ (4680741133, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78aub: steps 32492-32505 of the CASCADE78 chain. *)
