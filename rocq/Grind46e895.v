Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 820). *)
Lemma NUM78X1620 : 155151594 = S 155151593.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
