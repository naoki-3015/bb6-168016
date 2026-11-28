Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 45). *)
Lemma NUM64X102 : 59922986 = 59922988 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
