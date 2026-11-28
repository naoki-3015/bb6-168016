Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 19). *)
Lemma NUM65X6 : 68161606 = 2 * 34080800 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
