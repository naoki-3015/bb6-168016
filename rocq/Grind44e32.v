Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 127). *)
Lemma NUM76X381 : 1979593636 = 1979593638 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
