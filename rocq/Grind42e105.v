Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 193). *)
Lemma NUM74X572 : 141986628 = 2 * 70993311 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
