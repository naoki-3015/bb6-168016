Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 20). *)
Lemma NUM65X5 : 68161603 = 2 * 34080800 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
