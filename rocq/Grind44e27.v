Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 122). *)
Lemma NUM76X838 : 2198967363 = 2198967365 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
