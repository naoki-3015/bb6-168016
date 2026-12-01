Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 406). *)
Lemma NUM75X999 : 99029565 = 99029567 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
