Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 645). *)
Lemma NUM78X1216 : 345650304 = 345650306 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
