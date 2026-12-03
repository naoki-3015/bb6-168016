Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 823). *)
Lemma NUM78X1655 : 155151588 = 2 * 37326661 + 80498266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
