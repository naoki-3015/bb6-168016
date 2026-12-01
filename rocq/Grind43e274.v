Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 345). *)
Lemma NUM75X730 : 141912441 = S 141912440.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
