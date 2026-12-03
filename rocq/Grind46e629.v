Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 581). *)
Lemma NUM78X2755 : 568984470 = 2 * 284492234 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
