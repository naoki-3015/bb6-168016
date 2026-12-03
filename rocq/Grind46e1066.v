Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 975). *)
Lemma NUM78X4656 : 66004312 = 2 * 33002153 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
