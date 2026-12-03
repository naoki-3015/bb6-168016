Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1009). *)
Lemma NUM78X4080 : 60678046 = 2 * 30339021 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
