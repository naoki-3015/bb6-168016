Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 779). *)
Lemma NUM78X2019 : 186910812 = 2 * 60832968 + 65244876.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
