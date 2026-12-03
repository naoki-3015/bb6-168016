Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 719). *)
Lemma NUM78X2776 : 247525667 = 2 * 38275125 + 170975417.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
