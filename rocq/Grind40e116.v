Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 202). *)
Lemma NUM72X1165 : 108057421 = 108057423 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
