Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 424). *)
Lemma NUM75X328 : 89086052 = S 89086051.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
