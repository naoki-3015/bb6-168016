Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s4565 : 282077995 + 1 <= 726254230.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
