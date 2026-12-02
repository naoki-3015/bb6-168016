Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 121). *)
Lemma NUM76X837 : 2198967365 = 2198967367 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
