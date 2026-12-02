Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 32). *)
Lemma NUM77X16 : 59610922995 = S 59610922994.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
