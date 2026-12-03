Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 977). *)
Lemma NUM78X4653 : 66004310 = 66004312 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
