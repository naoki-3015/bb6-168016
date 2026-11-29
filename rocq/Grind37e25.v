Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 120). *)
Lemma NUM69X638 : 100573236 = 100573238 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
