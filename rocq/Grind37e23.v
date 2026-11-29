Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 119). *)
Lemma NUM69X633 : 100573238 = 100573240 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
