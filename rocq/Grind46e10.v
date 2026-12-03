Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1006). *)
Lemma NUM78X2013 : 60832968 = 2 * 30416482 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
