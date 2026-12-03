Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 577). *)
Lemma NUM78X2756 : 568984474 = 2 * 284492234 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
