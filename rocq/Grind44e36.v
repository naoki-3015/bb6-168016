Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 130). *)
Lemma NUM76X432 : 1685617849 = S 1685617848.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
