Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 635). *)
Lemma NUM78X1412 : 366381342 = 366381344 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
