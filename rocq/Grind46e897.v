Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 822). *)
Lemma NUM78X1654 : 155151588 = 155151590 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
