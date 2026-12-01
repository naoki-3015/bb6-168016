Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s8507 : 1822887020 <= 1846194004.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
