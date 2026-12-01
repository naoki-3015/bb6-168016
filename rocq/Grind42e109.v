Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 197). *)
Lemma NUM74X571 : 141986624 = 2 * 70993311 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
