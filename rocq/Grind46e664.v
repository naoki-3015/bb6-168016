Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 612). *)
Lemma NUM78X2194 : 472222516 = 2 * 121665941 + 228890634.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
