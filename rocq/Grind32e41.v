Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 46). *)
Lemma NUM64X107 : 59922984 = 59922986 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
