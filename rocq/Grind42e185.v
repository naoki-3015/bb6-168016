Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 265). *)
Lemma NUM74X882 : 42313751 = 2 * 14203612 + 13906527.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
