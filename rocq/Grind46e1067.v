Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 976). *)
Lemma NUM78X4657 : 66004312 = S 66004311.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
