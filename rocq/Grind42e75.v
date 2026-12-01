Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 166). *)
Lemma NUM74X781 : 300352427 = 2 * 115022160 + 70308107.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
