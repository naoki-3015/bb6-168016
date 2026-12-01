Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 300). *)
Lemma NUM75X1729 : 247732359 = 247732361 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
