Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 196). *)
Lemma NUM72X274 : 161636689 = 161636691 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
