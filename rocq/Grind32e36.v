Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 41). *)
Lemma NUM64X58 : 63215892 = 63215894 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
