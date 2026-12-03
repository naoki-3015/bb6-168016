Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 561). *)
Lemma NUM78X968 : 677569358 = 2 * 57600830 + 562367698.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
