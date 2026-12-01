Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 326). *)
Lemma NUM75X1407 : 171492350 = 171492352 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
