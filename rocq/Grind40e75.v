Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 166). *)
Lemma NUM72X725 : 242752934 = 2 * 121376463 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
