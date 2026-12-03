(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78apc. *)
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
               Grind46g701.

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

Lemma CASCADE78apc : forall w,
  hsteps (HB [31467; 19368; 2407; 1143; 718; 122; 20; 0] 62345 1 3 (repeat (1, 2) 218010 ++ (2189179, 2) :: (1, 1) :: repeat (1, 2) 5397912 ++ (1847938, 2) :: (1, 1) :: repeat (1, 2) 30339022 ++ (178158953, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [31467; 19368; 2407; 1143; 718; 122; 20; 0] 280355 1 436023 ((2189179, 2) :: (1, 1) :: repeat (1, 2) 5397912 ++ (1847938, 2) :: (1, 1) :: repeat (1, 2) 30339022 ++ (178158953, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 280355 with (62345 + 218010)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 436023 with (3 + 2 * 218010)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 29213: M pop12 (218010,) *)
  apply (pop12 218010 [31467; 19368; 2407; 1143; 718; 122; 20; 0] 62345 3 ((2189179, 2) :: (1, 1) :: repeat (1, 2) 5397912 ++ (1847938, 2) :: (1, 1) :: repeat (1, 2) 30339022 ++ (178158953, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78apd: steps 29214-29269 of the CASCADE78 chain. *)
